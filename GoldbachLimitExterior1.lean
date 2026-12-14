module
public import Goldbach.RectangleSoundness
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace GoldbachLimit
open Goldbach

def exteriorTree1 : CertTree :=
(.splitV (.splitS (.splitV (.splitS (.leaf 0 1) (.splitV (.splitS (.leaf 0 4) (.leaf 0 4)) (.splitS (.leaf 0 2) (.leaf 0 2)))) (.splitS (.leaf 0 1)
(.splitV (.splitS (.leaf 0 2) (.leaf 5 2)) (.splitS (.leaf 0 1) (.leaf 0 1))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 0 7)
(.leaf 0 7)) (.splitS (.leaf 0 4) (.leaf 0 4))) (.splitV (.splitS (.leaf 0 7) (.splitV (.leaf 0 9) (.leaf 17 7))) (.splitS (.leaf 12 4) (.splitV
(.leaf 14 5) (.leaf 11 4))))) (.splitS (.splitV (.leaf 8 3) (.leaf 7 2)) (.splitV (.splitS (.leaf 9 3) (.leaf 9 3)) (.splitS (.leaf 7 2) (.leaf 7
3))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 0 9) (.leaf 0 9)) (.leaf 17 7)) (.splitV (.splitS (.leaf 24 9) (.splitV (.leaf 27
11) (.leaf 22 9))) (.leaf 17 7))) (.splitS (.splitV (.leaf 14 5) (.leaf 11 4)) (.splitV (.leaf 14 5) (.leaf 11 4)))) (.splitV (.splitS (.splitV
(.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 27 11) (.leaf 23 9))) (.splitS (.leaf 18 7) (.leaf 18 7))) (.splitV (.splitS (.splitV
(.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 27 11) (.leaf 23 9))) (.splitS (.leaf 18 7) (.leaf 18 7)))) (.splitS (.splitV (.leaf 14 5) (.leaf 12 4))
(.splitV (.leaf 14 5) (.splitS (.leaf 12 4) (.leaf 12 5)))))) (.splitS (.splitV (.splitS (.leaf 9 3) (.splitV (.leaf 10 4) (.leaf 8 3))) (.splitS
(.leaf 7 3) (.leaf 7 3))) (.splitV (.splitS (.splitV (.leaf 10 4) (.leaf 9 3)) (.splitV (.leaf 10 4) (.leaf 9 3))) (.splitS (.leaf 7 3) (.splitV
(.leaf 8 3) (.leaf 7 3))))))) (.splitS (.splitV (.splitS (.leaf 5 2) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.leaf 5 2))) (.splitS (.splitV (.leaf
4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV (.splitS (.splitV
(.splitS (.leaf 6 2) (.leaf 6 2)) (.leaf 5 2)) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.leaf 5 2))) (.splitS (.splitV (.splitS (.splitV (.leaf 4
2) (.leaf 4 1)) (.splitV (.leaf 4 2) (.leaf 4 2))) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf 4 2)) (.splitV
(.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf
4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))))))))) (.splitS (.splitV (.splitS (.leaf 0 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 0 1)
(.leaf 0 1)))) (.splitS (.leaf 0 37) (.splitV (.splitS (.leaf 2 37) (.leaf 2 1)) (.splitS (.leaf 2 37) (.leaf 2 37))))) (.splitV (.splitS (.splitV
(.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 0 1) (.splitV (.leaf 3 1) (.splitS (.leaf 0 1) (.leaf 0
1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1)))
(.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.splitV (.leaf 4 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV
(.splitS (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.splitS (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 4 1) (.leaf 4 1)) (.leaf 3 1))))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS
(.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 0 1) (.leaf 0 1))) (.splitV (.splitS (.leaf 3 1) (.leaf
3 1)) (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 0 1) (.leaf 0 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 0 1) (.leaf 0 1)))))))) (.splitS (.splitV
(.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2
1)) (.splitS (.leaf 2 37) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV
(.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2
1))) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))
(.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))))))))))

theorem exteriorTree1_valid :
  checkCertTreeF ⟨1,4⟩ ⟨63,100⟩ exteriorTree1 50 69 100 4 63 200 = true := by
  decide

#print axioms exteriorTree1_valid
end GoldbachLimit
