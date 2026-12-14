module
public import Goldbach.RectangleSoundness
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace GoldbachLimit
open Goldbach

def exteriorTree4 : CertTree :=
(.splitV (.splitV (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3
1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3
1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 0 1) (.leaf 0 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1))
(.splitS (.splitV (.splitS (.leaf 0 1) (.leaf 0 1)) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1))))))) (.splitV (.splitV
(.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))
(.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV
(.leaf 2 1) (.leaf 2 1)) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))))))

theorem exteriorTree4_valid :
  checkCertTreeF ⟨1,4⟩ ⟨63,100⟩ exteriorTree4 69 71 100 36 63 200 = true := by
  decide

#print axioms exteriorTree4_valid
end GoldbachLimit
