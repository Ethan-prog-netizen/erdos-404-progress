# Erdős 404 Q2 at 3

Read Three.md for the argument and scope. This focused package contains the 40 project modules needed for P3Decay, including seven P3 modules. Use the pinned Lean and mathlib versions with access to the dependencies.

```sh
lake exe cache get
lake build Erdos404.P3Decay
lake env lean Audit3.lean
python3 verify3.py
sha256sum -c SHA256SUMS
```

The kernel evaluations in P3Table can take several minutes. The archive includes the local Lake log and the independent Python output. The proof of the endpoint is currently in Three.md only.
