module
public import Goldbach.RectangleSoundness
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace GoldbachLimit
open Goldbach

def exteriorTree3 : CertTree :=
(.splitV (.splitV (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 27 11) (.leaf 23 9))) (.splitS (.leaf 18 7)
(.leaf 18 7))) (.splitV (.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 28 11) (.leaf 23 9))) (.splitS (.leaf 18 7) (.leaf 18 7))))
(.splitS (.splitV (.splitS (.leaf 14 5) (.leaf 14 5)) (.splitS (.leaf 12 4) (.leaf 12 4))) (.splitV (.splitS (.leaf 14 5) (.leaf 14 6)) (.splitS
(.leaf 12 5) (.leaf 12 5))))) (.splitV (.splitS (.splitV (.leaf 10 4) (.leaf 9 3)) (.splitV (.leaf 10 4) (.splitS (.leaf 9 3) (.leaf 9 3)))) (.splitS
(.splitV (.leaf 8 3) (.leaf 7 3)) (.splitV (.leaf 8 3) (.leaf 7 3))))) (.splitV (.splitV (.splitS (.splitV (.leaf 6 2) (.leaf 6 2)) (.splitV (.leaf 6
2) (.leaf 6 2))) (.leaf 5 2)) (.splitV (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.splitS (.leaf
4 2) (.splitV (.leaf 5 2) (.leaf 4 2))) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 1) (.splitS (.splitV (.leaf 4 1) (.leaf 4 1))
(.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV (.leaf 4 1) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))
(.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))))))))

theorem exteriorTree3_valid :
  checkCertTreeF ⟨1,4⟩ ⟨63,100⟩ exteriorTree3 69 71 100 4 34 200 = true := by
  decide

#print axioms exteriorTree3_valid
end GoldbachLimit
