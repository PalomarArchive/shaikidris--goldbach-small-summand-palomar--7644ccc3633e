module
public import Goldbach.RectangleSoundness
@[expose] public section

/-!
# Unconditional `0.3701` Zero-Density Exponent Certificate (G1-T8, Release-1 Root 3)

Proves `zeroDensityExponent_certifies_03701_proved` unconditionally using pure
Lean-kernel `decide` over `QFrac` (`0` `native_decide`, `0` `Float`, `1652`
bisection leaves and `23` high-strip pieces).
-/

namespace Goldbach

def certTree03701 : CertTree :=
  (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 37 37) (.splitV (.splitS (.leaf 0 4) (.splitV
  (.splitS (.leaf 0 7) (.leaf 0 7)) (.splitS (.leaf 0 4) (.leaf 0 4)))) (.splitS (.leaf 0 2)
  (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.leaf 7 2))))) (.splitS (.leaf 37 37) (.splitV
  (.splitS (.leaf 5 2) (.leaf 5 2)) (.splitS (.leaf 0 1) (.splitV (.leaf 4 1) (.splitS (.leaf 3 1)
  (.leaf 4 1))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 23 9)
  (.leaf 17 7)) (.splitV (.splitS (.leaf 0 9) (.leaf 0 9)) (.leaf 17 7))) (.splitS (.splitV (.leaf
  14 5) (.leaf 11 4)) (.splitV (.leaf 14 5) (.leaf 11 4)))) (.splitV (.splitS (.splitV (.splitS
  (.leaf 0 9) (.splitV (.leaf 27 11) (.leaf 22 9))) (.leaf 17 7)) (.splitV (.splitS (.splitV (.leaf
  27 11) (.leaf 23 9)) (.splitV (.leaf 27 11) (.leaf 23 9))) (.splitS (.leaf 18 7) (.leaf 18 7))))
  (.splitS (.splitV (.leaf 14 5) (.leaf 11 4)) (.splitV (.leaf 14 5) (.splitS (.leaf 11 4) (.leaf 12
  4)))))) (.splitS (.splitV (.splitS (.leaf 9 3) (.leaf 9 3)) (.splitS (.leaf 7 2) (.leaf 7 3)))
  (.splitV (.splitS (.splitV (.leaf 10 4) (.leaf 8 3)) (.splitV (.leaf 10 4) (.leaf 9 3))) (.splitS
  (.leaf 7 3) (.splitV (.leaf 8 3) (.leaf 7 3)))))) (.splitV (.splitS (.splitV (.splitS (.splitV
  (.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 27 11) (.leaf 23 9))) (.splitS
  (.leaf 18 7) (.leaf 18 7))) (.splitV (.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf
  27 11) (.leaf 23 9))) (.splitS (.leaf 18 7) (.splitV (.leaf 20 8) (.leaf 17 7))))) (.splitS
  (.splitV (.splitS (.leaf 14 5) (.leaf 14 5)) (.splitS (.leaf 12 4) (.leaf 12 5))) (.splitV
  (.splitS (.leaf 14 5) (.splitV (.leaf 15 6) (.leaf 14 5))) (.splitS (.leaf 12 5) (.leaf 12 5)))))
  (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 28 11) (.leaf 23 9)) (.splitV (.leaf 28 11)
  (.leaf 23 9))) (.splitS (.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7))))
  (.splitV (.splitS (.splitV (.leaf 28 11) (.leaf 23 9)) (.splitV (.leaf 28 11) (.leaf 23 9)))
  (.splitS (.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7))))) (.splitS
  (.splitV (.splitS (.splitV (.leaf 15 6) (.leaf 14 5)) (.splitV (.leaf 15 6) (.leaf 14 5)))
  (.splitS (.leaf 12 5) (.leaf 12 5))) (.splitV (.splitS (.splitV (.leaf 15 6) (.leaf 14 5))
  (.splitV (.leaf 15 6) (.leaf 14 5))) (.splitS (.leaf 12 5) (.leaf 12 5)))))) (.splitS (.splitV
  (.splitS (.splitV (.leaf 10 4) (.splitS (.leaf 9 3) (.leaf 9 3))) (.splitV (.leaf 10 4) (.splitS
  (.leaf 9 3) (.leaf 9 3)))) (.splitS (.splitV (.leaf 8 3) (.leaf 7 3)) (.splitV (.leaf 8 3) (.leaf
  7 3)))) (.splitV (.splitS (.splitV (.leaf 10 4) (.splitS (.leaf 9 3) (.leaf 9 3))) (.splitV (.leaf
  10 4) (.splitS (.leaf 9 3) (.leaf 9 3)))) (.splitS (.splitV (.leaf 8 3) (.leaf 7 3)) (.splitV
  (.leaf 8 3) (.leaf 7 3))))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 6 2) (.leaf 6
  2)) (.leaf 5 2)) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.splitS (.leaf 5 2) (.leaf 5 2))))
  (.splitS (.splitV (.splitS (.leaf 4 1) (.splitV (.leaf 4 2) (.leaf 4 1))) (.splitS (.leaf 4 1)
  (.leaf 4 1))) (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf 4 1)) (.splitV (.splitS (.leaf 4 2)
  (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 1) (.leaf 4 1))
  (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))))) (.splitV (.splitS (.splitV (.splitS
  (.splitV (.leaf 6 2) (.leaf 6 2)) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.leaf 6 2)))
  (.splitS (.leaf 5 2) (.leaf 5 2))) (.splitV (.splitS (.splitV (.splitS (.leaf 6 2) (.leaf 6 2))
  (.splitS (.leaf 6 2) (.leaf 6 2))) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.splitS (.leaf 6 2)
  (.leaf 6 2)))) (.splitS (.leaf 5 2) (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.leaf 5 2)))))
  (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf
  4 2))) (.splitV (.splitS (.leaf 4 2) (.splitV (.leaf 5 2) (.leaf 4 2))) (.splitS (.leaf 4 2)
  (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.splitS
  (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.leaf 4 1)) (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 5 2) (.leaf 4
  2)) (.splitV (.leaf 5 2) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 2) (.leaf
  4 2)) (.splitV (.leaf 4 2) (.leaf 4 2)))) (.splitV (.splitS (.splitV (.leaf 5 2) (.splitS (.leaf 5
  2) (.leaf 5 2))) (.splitV (.leaf 5 2) (.splitS (.leaf 5 2) (.leaf 5 2)))) (.splitS (.splitV
  (.splitS (.leaf 4 2) (.leaf 4 2)) (.leaf 4 2)) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.leaf 4
  2))))) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV
  (.splitS (.leaf 4 2) (.splitV (.leaf 4 2) (.leaf 4 1))) (.splitS (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))))))))))
  (.splitS (.splitV (.splitS (.leaf 37 37) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS
  (.leaf 0 1) (.splitV (.leaf 3 1) (.leaf 0 1))))) (.splitS (.leaf 37 37) (.splitV (.splitS (.leaf 2
  1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.leaf 2 37) (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 37) (.leaf 2 37))))))) (.splitV (.splitS
  (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.splitV (.leaf 4 1)
  (.leaf 3 1)) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf
  3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.splitS (.leaf 0 1) (.leaf 0 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV
  (.leaf 3 1) (.leaf 0 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 0 1) (.leaf 0
  1))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 4 1)
  (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1))
  (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.splitV (.leaf
  4 1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))))))
  (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS
  (.splitV (.splitS (.splitV (.leaf 4 1) (.leaf 4 1)) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1)
  (.leaf 4 1)))) (.splitS (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))
  (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))) (.splitS (.leaf 3 1) (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4
  1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.splitV (.leaf 4 1) (.leaf 4 1)) (.splitV (.leaf 4
  1) (.splitS (.leaf 4 1) (.leaf 4 1)))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS (.leaf 3
  1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.splitV (.leaf 4
  1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1)
  (.leaf 3 1))))))) (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))
  (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))) (.splitS (.splitV (.splitS (.splitV
  (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))
  (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV (.splitS (.leaf 4 1) (.leaf 4
  1)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1)))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4 1)
  (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV
  (.leaf 4 1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.leaf 3 1)))))) (.splitS
  (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV
  (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.splitV
  (.leaf 4 1) (.leaf 3 1)))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4
  1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.leaf 3 1))))))) (.splitV (.splitS
  (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV
  (.leaf 4 1) (.splitS (.leaf 3 1) (.splitV (.leaf 4 1) (.leaf 3 1)))) (.splitV (.leaf 4 1) (.splitS
  (.splitV (.leaf 4 1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))))))
  (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1))
  (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1))))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4
  1) (.splitS (.splitV (.leaf 4 1) (.leaf 4 1)) (.splitV (.leaf 4 1) (.leaf 4 1)))) (.splitV (.leaf
  4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))))))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS
  (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV
  (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV
  (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)))
  (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3
  1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS
  (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3
  1))) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1)
  (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))))) (.splitS
  (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV
  (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf
  4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.splitS
  (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 4 1) (.leaf 3 1)))) (.splitV (.splitS (.leaf 4 1) (.leaf
  4 1)) (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1))))) (.splitV (.splitS (.leaf 4 1)
  (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3
  1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.leaf 3 1)))))) (.splitV (.splitS (.leaf 4 1)
  (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3
  1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3 1)))))) (.splitS
  (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.splitV (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1)))) (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))
  (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitS
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1))))) (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))
  (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 3
  1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV
  (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3
  1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))) (.splitS (.leaf 3 1)
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.splitS
  (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitS (.splitV (.splitS
  (.leaf 3 1) (.splitV (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3
  1)) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS
  (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1)
  (.leaf 3 1)))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))))) (.splitV (.splitS (.splitV (.splitS (.leaf 4 1)
  (.leaf 4 1)) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.leaf 3 1)))
  (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV
  (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS
  (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.leaf 3 1) (.leaf 3
  1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.leaf
  3 1) (.leaf 3 1))))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf
  3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1)
  (.leaf 3 1)))))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3
  1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf
  3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3
  1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4
  1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))))
  (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1)
  (.leaf 3 1))) (.splitV (.leaf 4 1) (.leaf 3 1))))) (.splitS (.splitV (.splitS (.splitV (.splitS
  (.splitV (.splitS (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1)
  (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1))) (.splitV (.leaf 3
  1) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf
  3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.leaf 3 1) (.leaf
  3 1)) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1)
  (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1)
  (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf
  3 1))))) (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1))
  (.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1))
  (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3 1)) (.splitV (.leaf 3 1) (.leaf 3
  1))))))))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS (.leaf 3
  1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3
  1)) (.leaf 3 1))) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3
  1)))))) (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV
  (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4
  1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))) (.splitS (.splitV (.splitS (.splitV
  (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1)))
  (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))
  (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.leaf 3 1) (.splitS (.leaf 3
  1) (.leaf 3 1))))) (.splitV (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1)) (.splitS
  (.splitV (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))) (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS
  (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))) (.splitS
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1))))
  (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1)
  (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf
  3 1) (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))
  (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1))))
  (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.leaf
  3 1)) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.leaf 3 1)
  (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf
  3 1))) (.leaf 3 1)) (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3 1)) (.splitV
  (.leaf 3 1) (.leaf 3 1))))) (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf
  3 1)))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.leaf 3
  1))) (.splitV (.leaf 4 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS
  (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.splitV (.splitS (.splitV
  (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1)))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3
  1)) (.splitV (.leaf 3 1) (.leaf 3 1))))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3
  1))) (.leaf 3 1))))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 0 1) (.splitV (.leaf 3 1) (.leaf 0 1))))
  (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 0 1)
  (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))))))) (.splitV (.splitS
  (.splitV (.leaf 3 1) (.leaf 3 1)) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS (.splitV (.splitS
  (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV
  (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))))))) (.splitS (.splitV
  (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
  (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1)
  (.leaf 2 1))))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.splitV (.leaf 2
  1) (.leaf 2 1)) (.splitV (.leaf 2 1) (.leaf 2 1)))))) (.splitV (.splitS (.splitV (.splitS (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.splitV
  (.splitS (.leaf 2 1) (.leaf 0 1)) (.leaf 2 1)) (.splitV (.splitS (.leaf 0 1) (.leaf 2 1)) (.leaf 2
  1))) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
  (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.leaf 2 1)) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf
  2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.splitV (.leaf 2 1) (.leaf 2
  1)) (.leaf 2 1)) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1)))) (.splitV (.splitS (.leaf
  2 1) (.leaf 2 1)) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.splitV (.leaf
  2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2
  1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.leaf 2 1))) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1)
  (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))))))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS
  (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 28 11) (.leaf 23 9)) (.splitV (.splitS (.leaf
  28 11) (.leaf 28 11)) (.leaf 23 9))) (.splitS (.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf
  20 8) (.leaf 17 7)))) (.splitV (.splitS (.splitV (.splitS (.leaf 28 11) (.leaf 28 11)) (.splitS
  (.leaf 23 9) (.leaf 23 9))) (.splitV (.leaf 28 11) (.leaf 23 9))) (.splitS (.splitV (.leaf 20 8)
  (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7))))) (.splitS (.splitV (.splitS (.splitV (.leaf 15
  6) (.leaf 14 5)) (.splitV (.leaf 15 6) (.leaf 14 5))) (.splitS (.leaf 12 4) (.leaf 12 4)))
  (.splitV (.splitS (.splitV (.leaf 13 6) (.leaf 14 5)) (.splitV (.leaf 15 6) (.leaf 14 5)))
  (.splitS (.leaf 12 4) (.leaf 10 4))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 27 11)
  (.leaf 22 9)) (.splitV (.leaf 26 11) (.leaf 22 8))) (.splitS (.leaf 18 7) (.leaf 16 7))) (.splitV
  (.splitS (.splitV (.leaf 26 10) (.leaf 21 8)) (.splitV (.leaf 25 10) (.leaf 21 8))) (.splitS
  (.leaf 17 7) (.leaf 17 7)))) (.splitS (.splitV (.splitS (.leaf 14 5) (.leaf 14 5)) (.leaf 10 4))
  (.splitV (.leaf 13 5) (.leaf 11 4))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 10 4)
  (.leaf 10 4)) (.splitS (.leaf 9 3) (.leaf 9 3))) (.splitV (.splitS (.leaf 10 4) (.leaf 10 4))
  (.splitS (.leaf 9 3) (.leaf 9 3)))) (.splitS (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS
  (.leaf 7 3) (.leaf 7 3))) (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS (.leaf 7 3) (.leaf 7
  3))))) (.splitV (.splitS (.splitV (.leaf 10 4) (.splitS (.leaf 9 3) (.leaf 8 3))) (.splitV (.leaf
  9 4) (.leaf 8 3))) (.splitS (.splitV (.leaf 8 3) (.leaf 6 3)) (.splitV (.leaf 7 3) (.leaf 6
  3)))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 23 9) (.leaf 23 9)) (.leaf 16
  7)) (.splitV (.splitS (.leaf 22 9) (.leaf 22 9)) (.leaf 16 6))) (.splitS (.splitV (.leaf 13 5)
  (.leaf 11 4)) (.splitV (.leaf 13 5) (.leaf 10 4)))) (.splitV (.splitS (.splitV (.leaf 22 9) (.leaf
  16 6)) (.splitV (.leaf 21 9) (.leaf 15 6))) (.splitS (.splitV (.leaf 12 5) (.leaf 10 4)) (.splitV
  (.leaf 12 5) (.leaf 10 4))))) (.splitS (.splitV (.splitS (.splitV (.leaf 9 4) (.leaf 8 3)) (.leaf
  8 3)) (.splitS (.splitV (.leaf 7 3) (.leaf 6 3)) (.leaf 6 3))) (.splitV (.splitS (.leaf 8 3)
  (.leaf 8 3)) (.splitS (.leaf 6 3) (.leaf 6 3)))))) (.splitS (.splitV (.splitS (.splitV (.splitS
  (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.splitS (.leaf 6 2) (.leaf 6 2))) (.splitV (.splitS
  (.splitV (.leaf 7 2) (.leaf 6 2)) (.leaf 6 2)) (.splitS (.leaf 6 2) (.leaf 5 2)))) (.splitS
  (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.leaf 5 2)) (.splitV (.splitS (.splitV (.splitS (.leaf
  5 2) (.leaf 5 2)) (.leaf 5 2)) (.leaf 5 2)) (.leaf 5 2)))) (.splitV (.splitS (.splitV (.leaf 6 2)
  (.leaf 5 2)) (.leaf 5 2)) (.splitS (.leaf 5 2) (.leaf 5 2)))) (.splitS (.splitV (.splitS (.splitV
  (.splitS (.splitV (.leaf 4 2) (.splitS (.leaf 4 2) (.leaf 4 2))) (.leaf 4 2)) (.splitS (.splitV
  (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.splitS (.leaf 4 2)
  (.splitV (.leaf 4 2) (.leaf 4 2))) (.splitS (.leaf 4 2) (.leaf 4 2))))) (.splitV (.splitS (.leaf 4
  2) (.leaf 4 2)) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4
  2))) (.splitV (.leaf 4 2) (.leaf 4 2))))) (.splitS (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf 4
  1)) (.splitV (.leaf 4 2) (.leaf 4 1))) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4
  1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV (.splitS (.splitV (.splitS
  (.leaf 4 2) (.leaf 4 2)) (.leaf 4 1)) (.leaf 4 2)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4
  1) (.leaf 3 1))) (.splitV (.leaf 4 1) (.leaf 3 1)))))) (.splitV (.splitS (.splitV (.leaf 4 2)
  (.splitS (.leaf 4 2) (.leaf 4 2))) (.leaf 4 2)) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4
  2)) (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.leaf 3 1)))) (.splitV
  (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 3 1) (.leaf 3 1))))))) (.splitV (.splitS
  (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.splitS (.leaf 5 2) (.leaf 4 2))) (.splitV (.leaf 5 2)
  (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS
  (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS
  (.leaf 4 2) (.leaf 3 2)) (.leaf 3 1)))) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf
  3 1) (.leaf 3 1))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 21 8)
  (.leaf 15 6)) (.splitV (.leaf 20 8) (.leaf 14 6))) (.splitS (.leaf 11 4) (.leaf 11 4))) (.splitV
  (.splitS (.splitV (.leaf 20 8) (.leaf 14 6)) (.splitV (.leaf 19 8) (.leaf 13 6))) (.splitS (.leaf
  10 4) (.leaf 10 4)))) (.splitS (.splitV (.splitS (.leaf 8 3) (.leaf 7 3)) (.splitS (.leaf 6 2)
  (.leaf 6 2))) (.splitV (.splitS (.leaf 7 3) (.leaf 7 3)) (.splitS (.leaf 6 2) (.leaf 5 2)))))
  (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 19 8) (.leaf 13 5)) (.splitV (.leaf 18 7)
  (.leaf 13 5))) (.splitS (.leaf 10 4) (.leaf 10 4))) (.splitV (.splitS (.splitV (.leaf 18 7) (.leaf
  12 5)) (.splitV (.splitS (.leaf 17 7) (.leaf 17 7)) (.leaf 12 5))) (.splitS (.leaf 9 4) (.splitV
  (.leaf 9 4) (.leaf 8 3))))) (.splitS (.splitV (.splitS (.leaf 7 3) (.leaf 7 3)) (.leaf 5 2))
  (.splitV (.splitS (.splitV (.leaf 7 3) (.leaf 6 3)) (.splitV (.leaf 6 3) (.splitS (.leaf 6 3)
  (.leaf 6 2)))) (.splitS (.leaf 5 2) (.leaf 5 2)))))) (.splitS (.splitV (.splitS (.splitV (.leaf 5
  2) (.leaf 4 2)) (.splitV (.splitS (.leaf 5 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))))
  (.splitS (.splitV (.splitS (.leaf 4 2) (.splitV (.leaf 4 2) (.leaf 3 2))) (.leaf 3 1)) (.splitV
  (.splitS (.leaf 3 2) (.leaf 3 2)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.splitS (.leaf 4 2)
  (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.splitS (.leaf 4 2) (.splitV (.leaf 4 2)
  (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 2) (.leaf 3 2)) (.splitV (.splitS
  (.leaf 4 2) (.leaf 3 2)) (.leaf 3 2))))) (.splitS (.splitV (.splitS (.leaf 3 2) (.leaf 3 2))
  (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1)
  (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1)))))))) (.splitS (.splitV (.splitS
  (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 3 1)) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))
  (.splitV (.leaf 3 1) (.leaf 3 1)))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3
  1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3
  1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1)) (.splitV (.splitS
  (.splitV (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.leaf 3
  1) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS
  (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitS (.splitV (.splitS
  (.leaf 3 1) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
  (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)))) (.splitV (.splitS (.splitV
  (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2
  1)) (.leaf 2 1))))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 3
  1) (.leaf 3 1)) (.leaf 2 1)) (.splitV (.leaf 3 1) (.leaf 2 1)))))) (.splitV (.splitS (.splitV
  (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.leaf 3
  1))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 2 1) (.leaf 2
  1)) (.leaf 2 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))
  (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2
  1)) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf
  2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2
  1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)))) (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2
  1) (.leaf 2 1))) (.leaf 2 1)) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf
  2 1) (.leaf 2 1))) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.leaf 2
  1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS
  (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf
  2 1)) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2
  1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2
  1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))))) (.splitV (.splitS (.splitV
  (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS
  (.leaf 3 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.leaf
  2 1))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 2 1)) (.leaf 2 1)))
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1)
  (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))))) (.splitS (.splitV (.splitS (.splitV (.leaf 2
  1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2
  1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
  (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
  (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS
  (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
  (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.splitS (.leaf 2 1)
  (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))))) (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2
  1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2
  1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2
  1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1)
  (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
  (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS
  (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2
  1))))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2
  1) (.leaf 2 1)))) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1)
  (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf
  2 1) (.leaf 2 1)))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
  (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1)
  (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
  (.leaf 2 1))))) (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf
  2 1)) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV
  (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1)
  (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf
  2 1) (.leaf 2 1)))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
  (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
  (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
  1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV
  (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
  (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS
  (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2
  1)) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))))))))))))))))

def highStrip03701 : List (QFrac × ℕ × ℕ) := [
  (⟨62991, 3094000⟩, 18, 7),
  (⟨62991, 2912000⟩, 17, 7),
  (⟨25, 1092⟩, 16, 7),
  (⟨20997, 910000⟩, 16, 6),
  (⟨62991, 2548000⟩, 15, 6),
  (⟨62991, 2366000⟩, 14, 6),
  (⟨5, 182⟩, 13, 6),
  (⟨20997, 728000⟩, 13, 5),
  (⟨62991, 2002000⟩, 12, 5),
  (⟨25, 728⟩, 11, 5),
  (⟨62991, 1820000⟩, 11, 4),
  (⟨6999, 182000⟩, 10, 4),
  (⟨62991, 1456000⟩, 9, 4),
  (⟨25, 546⟩, 8, 4),
  (⟨62991, 1274000⟩, 8, 3),
  (⟨20997, 364000⟩, 7, 3),
  (⟨25, 364⟩, 6, 3),
  (⟨62991, 910000⟩, 6, 2),
  (⟨62991, 728000⟩, 5, 2),
  (⟨20997, 182000⟩, 4, 2),
  (⟨25, 182⟩, 3, 2),
  (⟨62991, 364000⟩, 3, 1),
  (⟨62993, 200000⟩, 2, 1)
]

theorem certTree03701_valid :
    checkCertTreeF ⟨1, 4⟩ ⟨62991, 100000⟩ certTree03701
      50 97 100 4000 62991 200000 = true := by
  decide

theorem highStrip03701_valid :
    checkHighStripF ⟨62991, 100000⟩ ⟨1, 4⟩ ⟨91, 50⟩
      ⟨1, 50⟩ ⟨62991, 200000⟩ highStrip03701 = true := by
  decide

/-- **Release-1 Root 3 (Unconditional `0.3701` Zero-Density Exponent Certificate, Appendix D).** -/
theorem zeroDensityExponent_certifies_03701_proved :
    let θ : ℝ := 3 / 4
    let u : ℝ := 62991 / 100000
    let d : ℝ := 1 - θ
    let v : ℝ := max d (u / 2)
    (u < θ ∧ u + v < 1 ∧ u + d + 2 * ((1 : ℝ) / 50) < 1) ∧
    (∀ s ν : ℝ, (1 : ℝ) / 2 ≤ s → s ≤ (97 : ℝ) / 100 →
      (1 : ℝ) / 50 ≤ ν → ν ≤ v → 0 < zeroDensityMargin θ u s ν) ∧
    (∀ ν : ℝ, (1 : ℝ) / 50 ≤ ν → ν ≤ v →
      ∃ k_u k_d : ℕ, 1 ≤ k_u ∧ k_u ≤ 36 ∧ 1 ≤ k_d ∧ k_d ≤ 36 ∧
        u ≤ (k_u : ℝ) * (6 * ((97 : ℝ) / 100) - 4) * ν ∧
        d ≤ (k_d : ℝ) * (6 * ((97 : ℝ) / 100) - 4) * ν ∧
        ((k_u + k_d : ℕ) : ℝ) * ν < 1) := by
  intro θ u d v
  have hv_eq : v = (62991 : ℝ) / 200000 := by
    dsimp [v, d, θ, u]; norm_num
  have hd_eq : d = (1 : ℝ) / 4 := by
    dsimp [d, θ]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_eq, hd_eq]; dsimp [θ, u]; norm_num
  · intro s ν hs1 hs2 hν1 hν2
    rw [hv_eq] at hν2
    have h := checkCertTreeF_sound (θ := 3 / 4) (d := ⟨1, 4⟩) (u := ⟨62991, 100000⟩)
      (by unfold QFrac.val; norm_num) (by norm_num) (by norm_num) (by norm_num)
      certTree03701 50 97 100 4000 62991 200000
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      certTree03701_valid s ν
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
    simpa [θ, u, QFrac.val] using h
  · intro ν hν1 hν2
    rw [hv_eq] at hν2
    have h := checkHighStripF_sound (u := ⟨62991, 100000⟩) (d := ⟨1, 4⟩) (scale := ⟨91, 50⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      highStrip03701 ⟨1, 50⟩ ⟨62991, 200000⟩
      (by norm_num) (by norm_num) highStrip03701_valid ν
      (by unfold QFrac.val; norm_num; exact hν1)
      (by unfold QFrac.val; norm_num; exact hν2)
    have hsc : (QFrac.mk 91 50).val = 6 * ((97 : ℝ) / 100) - 4 := by unfold QFrac.val; norm_num
    have hu_v : (QFrac.mk 62991 100000).val = u := by unfold QFrac.val; dsimp [u]; norm_num
    have hd_v : (QFrac.mk 1 4).val = d := by unfold QFrac.val; rw [hd_eq]; norm_num
    simpa [hsc, hu_v, hd_v] using h

end Goldbach
