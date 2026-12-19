#!/usr/bin/env python3
"""Rebuild and verify the exact 36a overlay against the pinned Sonny source."""
import argparse
import copy
import hashlib
import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from independent import below_pair,laguerre,positive_ray,scale

HERE = Path(__file__).resolve().parent
URL = "https://raw.githubusercontent.com/SonnyChecksIn/sphere-packing-4d-36a/aafe2a2ec47f891d035d542dcc33f89c582ecedb/"
BASEHASH = "6b4593b08ac65868048d631ef1cef51e47cd57a3d04e8e9f121d3a8293de9fb6"
CHECKHASH = "82915149027371a703dab0628e9adb523c7ea75e1e0d185f3ff008f023ca5bf0"

def require(ok,label):
    if not ok: raise ValueError(label)

def get(path,name,digest):
    s=Path(path).read_bytes() if path else urlopen(URL+name, timeout=45).read()
    require(hashlib.sha256(s).hexdigest()==digest, 'wrong pinned upstream '+name)
    return s

def exact_data(raw):
    def nofloat(x): raise ValueError('JSON floats forbidden')
    return json.loads(raw,parse_float=nofloat,parse_constant=nofloat)

def pd(B):
    n=len(B)
    M=[[F(x) for x in row] for row in B]
    require(all(len(row)==n for row in M),'block dimension')
    require(all(M[i][j]==M[j][i] for i in range(n) for j in range(n)),'block symmetry')
    for i in range(n):
        d=M[i][i]
        require(d>0,'positive definiteness')
        for j in range(i+1,n):
            for k in range(i+1,n): M[j][k]-=M[j][i]*M[i][k]/d

def transfer(base,d):
    a=d['A_blocks']; old=base['A_blocks']
    require(a[1:]==old[1:] and [row[1:] for row in a[0][1:]]==[row[1:] for row in old[0][1:]],'changed three-point input')
    allowed={'c_laguerre','A_blocks','exact_bound','claimed_upper_bound'}
    require(set(base)==set(d) and all(d[k]==base[k] for k in base if k not in allowed),'changed geometry or ansatz')
    require(len(d['c_laguerre'])==base['D2']+1,'wrong vector size')
    for A in a: pd(A)
    def bound(cert):
        c=list(map(F,cert['c_laguerre']))
        q0=sum((-1)**k*x for k,x in enumerate(c))
        require(q0==1,'wrong Fourier normalization')
        return F(cert['rho0'])**2/128*(sum(c)+F(cert['A_blocks'][0][0][0]))/q0
    final,prev=bound(d),bound(base)
    require(prev==F(base['exact_bound']),'pinned objective mismatch')
    require(final==F(d['exact_bound']) and final<=F(d['claimed_upper_bound'])<prev,'false objective')
    return final,prev

def apply(base,patch):
    d=copy.deepcopy(base)
    for k in ('c_laguerre','exact_bound','claimed_upper_bound'):d[k]=patch[k]
    if 'origin_column' in patch:
        for i,x in enumerate(patch['origin_column']):
            d['A_blocks'][0][i][0]=d['A_blocks'][0][0][i]=x
    return d

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--base',help='local pinned Sonny certificate (downloaded by default)')
    p.add_argument('--checker',help='local pinned Sonny verify.py (downloaded by default)')
    p.add_argument('--full',action='store_true',help='also recompute both unchanged 3D sign proofs')
    p.add_argument('--emit',help='save reconstructed certificate to requested path')
    ns=p.parse_args()
    base=exact_data(get(ns.base,'cert_36a.json',BASEHASH))
    patch=exact_data((HERE/'overlay.json').read_bytes())
    d=apply(base,patch)
    final,prev=transfer(base,d)
    print('Exact endpoint:',final,'; conservative upper bound:',d['claimed_upper_bound'])
    print('Exact gain over pinned endpoint:',prev-final)
    if ns.emit: Path(ns.emit).write_text(json.dumps(d,indent=2)+'\n')
    r,R=F(d['rho0']),F(d['rho1']);c=list(map(F,d['c_laguerre']))
    P=laguerre(c); Q=laguerre(c,True)
    print('Own checker: exact Bernstein cells (tail, Fourier):',positive_ray(scale(P,-1),R),positive_ray(Q,F(0)))
    print('Own checker: alternate exponential-polynomial Arb pair cells:',below_pair(d,P,r,R))
    with TemporaryDirectory() as tmp:
        cp=Path(tmp)/'sonny_verify.py';cp.write_bytes(get(ns.checker,'verify.py',CHECKHASH))
        spec=importlib.util.spec_from_file_location('sonny_verify',cp)
        v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
        v.flint.ctx.prec=256
        cc=v.check_layer0_exact_schema(d)
        v.check_layer1_exact_psd(cc['A_blocks'])
        pm,_=v.check_layer2_exact_sturm(cc)
        params=v.build_arb_params(cc,pm)
        print('Pinned checker: exact schema, LDL, Sturm; 256-bit Arb pair:',v.check_layer3_arb_pair(params))
        if ns.full:
            print('Pinned checker: full all-short 3D replay:',v.check_layer4_arb_short(params))
            print('Pinned checker: full far-opposite 3D replay:',v.check_layer5_arb_far(params))
        else:
            print('Both global triangle sign checks inherited strictly by exact unchanged-input comparison.')
    def control(label,func):
        try: func()
        except ValueError: print('Rejected control:',label)
        else: raise ValueError('negative control accepted: '+label)
    for label in ('overclaim','annulus','geometry','indefinite origin'):
        bad=copy.deepcopy(d)
        if label=='overclaim':bad['claimed_upper_bound']='1/10'
        elif label=='annulus':bad['A_blocks'][1][0][0]='0'
        elif label=='geometry':bad['beta']='1/3'
        else:bad['A_blocks'][0][0][0]='-1'
        control(label,lambda:transfer(base,bad))
    control('wrong Fourier sign',lambda:positive_ray(scale(Q,-1),F(0)))
    control('wrong far-tail sign',lambda:positive_ray(P,R))
    bad=copy.deepcopy(d)
    badpoly=P[:];badpoly[0]+=F(1)
    control('pair positivity',lambda:below_pair(bad,badpoly,r,R))
    print('PASS')
if __name__=='__main__': main()
