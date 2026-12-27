## Reproducibility log

- Selected the sharp target and excluded the diagonal baseline described in #940.
- Derived the circular Bargmann angular coefficients and bounded the radial integrals by directed rational arithmetic; no general pure-state claim is made.
- Ran `python3 certificate.py`; all assertions passed. For n=2 to 7, the displayed Wigner upper endpoints are 1.7289934832, 1.9766851052, 2.1913679375, 2.3835089691, 2.5590448007, 2.7218500863. The displayed Husimi lower endpoints for the locally treated ranges are 2.0000000000, 1.9870312500, 2.3822458739, 2.6941522180, 2.8606743885, 2.7597360099. These displays are rounded; the checker uses exact values. No official OpenRSI checker applies.
