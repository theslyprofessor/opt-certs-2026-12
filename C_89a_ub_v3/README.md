# C_89a Upper Bound Certificate (K = 32, 245,760-block Step Graphon)

Standalone zero-float pure-Python 3 stdlib verifier (`verify_c89a_ub.py`) and compressed exact certificate (`certificate.json`, `certificate_data.bin.gz`) certifying `C_89a <= 0.0301388300390373`.

## Replay

```bash
python3 -W error verify_c89a_ub.py
```

## License and Attribution

The coarse 192-group block structure and base initialization are adapted from `[Du2026-89a]` under CC BY-NC-SA 4.0; accordingly this adapted certificate bundle is shared under CC BY-NC-SA 4.0.
