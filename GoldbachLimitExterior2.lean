module
public import Goldbach.RectangleSoundness
@[expose] public section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace GoldbachLimit
open Goldbach

def exteriorTree2 : CertTree :=
(.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 28 11) (.leaf 23 9)) (.splitV (.leaf 28 11)
(.leaf 23 9))) (.splitS (.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7)))) (.splitV (.splitS (.splitV (.leaf 28 11) (.leaf 23
9)) (.splitV (.leaf 28 11) (.leaf 23 9))) (.splitS (.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7))))) (.splitS (.splitV
(.splitS (.splitV (.leaf 15 6) (.leaf 14 5)) (.splitV (.leaf 15 6) (.leaf 14 5))) (.splitS (.leaf 12 5) (.leaf 12 5))) (.splitV (.splitS (.splitV
(.leaf 15 6) (.leaf 14 5)) (.splitV (.leaf 15 6) (.leaf 14 5))) (.splitS (.leaf 12 5) (.leaf 12 4))))) (.splitV (.splitS (.splitV (.splitS (.splitV
(.splitS (.leaf 28 11) (.leaf 28 11)) (.leaf 23 9)) (.splitV (.splitS (.leaf 28 11) (.leaf 28 11)) (.splitS (.leaf 23 9) (.leaf 23 9)))) (.splitS
(.splitV (.leaf 20 8) (.leaf 17 7)) (.splitV (.leaf 20 8) (.leaf 17 7)))) (.splitV (.splitS (.splitV (.leaf 27 11) (.leaf 23 9)) (.splitV (.leaf 27
11) (.leaf 22 9))) (.splitS (.splitV (.leaf 19 8) (.leaf 17 7)) (.leaf 18 7)))) (.splitS (.splitV (.splitS (.splitV (.leaf 15 6) (.leaf 14 5))
(.splitV (.leaf 13 6) (.leaf 14 5))) (.splitS (.leaf 12 4) (.leaf 12 4))) (.splitV (.splitS (.splitV (.leaf 15 6) (.leaf 13 5)) (.leaf 14 5)) (.splitS
(.leaf 10 4) (.leaf 10 4)))))) (.splitS (.splitV (.splitS (.splitV (.leaf 10 4) (.splitS (.leaf 9 3) (.leaf 9 3))) (.splitV (.splitS (.leaf 10 4)
(.leaf 10 4)) (.splitS (.leaf 9 3) (.leaf 9 3)))) (.splitS (.splitV (.leaf 8 3) (.leaf 7 3)) (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS
(.leaf 7 3) (.leaf 7 3))))) (.splitV (.splitS (.splitV (.splitS (.leaf 10 4) (.leaf 10 4)) (.splitS (.leaf 9 3) (.leaf 9 3))) (.splitV (.leaf 10 4)
(.splitS (.leaf 9 3) (.leaf 8 3)))) (.splitS (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS (.leaf 7 3) (.leaf 7 3))) (.splitV (.splitS (.leaf 8
3) (.leaf 7 3)) (.splitS (.leaf 7 3) (.leaf 6 3))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 26 10) (.leaf 22 8))
(.splitV (.leaf 26 10) (.leaf 21 8))) (.splitS (.leaf 17 7) (.leaf 17 7))) (.splitV (.splitS (.leaf 23 9) (.leaf 23 9)) (.leaf 16 7))) (.splitS
(.splitV (.splitS (.leaf 14 5) (.leaf 13 5)) (.leaf 11 4)) (.splitV (.leaf 13 5) (.leaf 11 4)))) (.splitV (.splitS (.splitV (.splitS (.leaf 22 9)
(.leaf 22 9)) (.leaf 16 6)) (.splitV (.leaf 22 9) (.leaf 16 6))) (.splitS (.splitV (.leaf 13 5) (.leaf 10 4)) (.splitV (.leaf 12 5) (.leaf 10 4)))))
(.splitS (.splitV (.splitS (.splitV (.leaf 9 4) (.leaf 8 3)) (.splitV (.leaf 9 4) (.leaf 8 3))) (.splitS (.splitV (.leaf 7 3) (.leaf 6 3)) (.splitV
(.leaf 7 3) (.leaf 6 3)))) (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS (.splitV (.leaf 7 3) (.leaf 6 2)) (.leaf 6 3)))))) (.splitS (.splitV
(.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.splitS (.leaf 6 2) (.leaf 6 2))) (.splitV (.splitS (.leaf 6 2) (.splitV (.leaf
7 2) (.leaf 6 2))) (.splitS (.leaf 6 2) (.leaf 6 2)))) (.splitS (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.leaf 5 2)) (.splitV (.splitS (.leaf 5 2)
(.leaf 5 2)) (.leaf 5 2)))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 7 2) (.leaf 6 2)) (.splitV (.leaf 7 2) (.leaf 6 2))) (.splitS (.leaf 6
2) (.leaf 5 2))) (.splitV (.splitS (.leaf 6 2) (.leaf 6 2)) (.leaf 5 2))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.leaf
5 2)) (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.leaf 5 2))) (.leaf 5 2)) (.leaf 5 2)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV
(.leaf 5 2) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.leaf 5 2) (.splitS (.leaf 4 2) (.leaf 5 2)))) (.splitS (.splitV (.leaf 4 2) (.leaf 4 2))
(.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.leaf 4 2)))) (.splitV (.splitS (.splitV (.leaf 5 2) (.splitS (.leaf 5 2) (.leaf 5 2))) (.splitV (.leaf 4
2) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.splitS (.leaf
4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2)))))) (.splitS (.splitV (.splitS (.leaf 4 2) (.splitV (.leaf 4 2) (.leaf 4 1))) (.splitS (.splitV
(.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))))) (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf
4 1)) (.splitV (.leaf 4 2) (.leaf 4 1))) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1)
(.leaf 4 1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf 4 2)) (.splitV
(.leaf 4 2) (.leaf 4 2))) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))))) (.splitV
(.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.leaf 4
1)) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.leaf 4 1))) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1)
(.splitS (.leaf 4 1) (.leaf 3 1))))) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.leaf 3 1)))
(.splitV (.leaf 4 1) (.leaf 3 1)))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 6 2) (.leaf 5 2)) (.leaf 5 2)) (.splitS (.leaf 5 2) (.leaf
5 2))) (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.splitS (.splitV (.leaf 4 2) (.leaf 4 2))
(.leaf 4 2)) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1))) (.splitV (.splitS (.leaf 4
2) (.leaf 4 2)) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 3 2))
(.leaf 3 1)) (.leaf 3 1))))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 21 8) (.leaf 15 6)) (.splitV (.leaf 20 8) (.leaf
14 6))) (.splitS (.splitV (.leaf 12 5) (.leaf 10 4)) (.leaf 11 4))) (.splitV (.splitS (.splitV (.leaf 20 8) (.leaf 14 6)) (.splitV (.leaf 19 8) (.leaf
14 6))) (.splitS (.leaf 10 4) (.leaf 10 4)))) (.splitS (.splitV (.splitS (.leaf 8 3) (.leaf 8 3)) (.splitS (.leaf 6 3) (.leaf 6 2))) (.splitV (.splitS
(.leaf 7 3) (.leaf 7 3)) (.splitS (.leaf 6 2) (.leaf 6 2))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 19 8) (.leaf 13 5)) (.splitV (.leaf
18 7) (.leaf 13 5))) (.splitS (.leaf 10 4) (.splitV (.leaf 10 4) (.leaf 8 3)))) (.splitV (.splitS (.splitV (.leaf 18 7) (.leaf 12 5)) (.splitV
(.splitS (.leaf 17 7) (.leaf 17 7)) (.splitS (.leaf 12 5) (.leaf 12 5)))) (.splitS (.splitV (.leaf 10 4) (.leaf 8 3)) (.splitV (.leaf 9 4) (.leaf 8
3))))) (.splitS (.splitV (.splitS (.leaf 7 3) (.leaf 7 3)) (.splitS (.leaf 5 2) (.leaf 5 2))) (.splitV (.splitS (.splitV (.leaf 7 3) (.leaf 6 3))
(.splitV (.splitS (.leaf 6 3) (.leaf 6 3)) (.splitS (.leaf 6 3) (.leaf 6 2)))) (.splitS (.leaf 5 2) (.splitV (.leaf 5 2) (.splitS (.leaf 5 2) (.leaf 4
2)))))))) (.splitS (.splitV (.splitS (.splitV (.leaf 5 2) (.leaf 4 2)) (.splitV (.splitS (.leaf 5 2) (.leaf 5 2)) (.splitS (.leaf 4 2) (.leaf 4 2))))
(.splitS (.splitV (.splitS (.leaf 4 2) (.splitV (.leaf 4 2) (.leaf 3 2))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 2) (.leaf 3
2)) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 4 2) (.leaf 4 2)) (.splitS (.leaf 4 2) (.leaf 4 2))) (.splitV
(.splitS (.leaf 4 2) (.splitV (.leaf 4 2) (.splitS (.leaf 4 2) (.leaf 4 2)))) (.splitS (.splitV (.leaf 4 2) (.leaf 3 2)) (.splitV (.splitS (.leaf 4 2)
(.leaf 3 2)) (.splitS (.leaf 3 2) (.leaf 3 2)))))) (.splitS (.splitV (.splitS (.leaf 3 2) (.leaf 3 2)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV
(.splitS (.splitV (.leaf 3 2) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.splitV (.leaf 3 1) (.splitS
(.leaf 3 1) (.leaf 3 1)))))))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4
1) (.splitS (.leaf 4 1) (.leaf 4 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 4 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 4
1) (.leaf 4 1)) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS
(.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.splitV (.leaf 4 1) (.splitS (.leaf 4 1) (.leaf 3 1))) (.splitV (.leaf 4 1) (.splitS (.leaf 3 1) (.leaf
3 1)))) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3
1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitS (.leaf 3 1) (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitS
(.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))))) (.splitS (.leaf 3 1) (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf 3 1) (.leaf 3
1)) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)))))) (.splitV (.splitS (.splitV (.splitS (.splitV (.leaf 4 1) (.leaf 3 1)) (.leaf 3 1)) (.splitS (.leaf
3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.leaf 3 1) (.leaf 3 1)))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1)
(.leaf 3 1)))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf
3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.splitS (.leaf 3 1)
(.leaf 3 1)) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.leaf
3 1) (.leaf 3 1)) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 3 1)) (.splitV (.leaf 3 1) (.leaf 3 1))) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1)
(.leaf 3 1)) (.leaf 3 1))))) (.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3
1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf
3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 3 1) (.splitV (.leaf 3 1) (.leaf 3
1))) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 2
1)))))) (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.leaf 3 1)) (.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.leaf
3 1)) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.splitV (.splitS
(.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS (.splitV
(.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 3 1) (.leaf 3 1))))
(.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1)
(.leaf 2 1)) (.leaf 2 1)))) (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))) (.splitS (.splitV (.splitS (.splitV
(.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS
(.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.leaf
2 1)) (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS
(.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))))))
(.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2
1))) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.leaf 2 1) (.leaf 2 1)))
(.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
(.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1))))) (.splitS (.splitV
(.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))
(.splitV (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf
2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
(.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS
(.splitV (.leaf 2 1) (.leaf 2 1)) (.splitV (.leaf 2 1) (.leaf 2 1))) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
(.leaf 2 1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf
2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
(.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.splitS (.leaf 2
1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))))) (.splitV
(.splitS (.splitV (.splitS (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 3 1))) (.splitV (.leaf 3 1) (.splitS (.leaf 3 1) (.leaf 2 1)))) (.splitS
(.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.leaf 2 1)) (.leaf 2 1))) (.splitV (.splitS (.splitV (.splitS (.leaf 3 1) (.leaf 3 1)) (.splitS (.leaf 2
1) (.leaf 2 1))) (.splitV (.splitS (.splitV (.leaf 3 1) (.leaf 2 1)) (.splitV (.splitS (.leaf 3 1) (.leaf 2 1)) (.leaf 2 1))) (.splitS (.leaf 2 1)
(.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2
1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))))
(.splitS (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
(.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1)
(.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2
1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
(.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2
1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
(.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2
1))))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
(.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2
1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
(.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))
(.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))))))
(.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
(.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))))) (.splitS (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
(.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf
2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
(.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2
1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
(.leaf 2 1))) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1)
(.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2
1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))
(.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2
1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
(.leaf 2 1)))))))) (.splitS (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2
1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))
(.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
(.leaf 2 1))))) (.splitV (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2
1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1))
(.splitS (.leaf 2 1) (.leaf 2 1))))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.splitV (.leaf 2 1) (.splitS (.leaf 2 1)
(.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2
1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS
(.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))))) (.splitS
(.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS
(.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf
2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV
(.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1)))) (.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
(.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))) (.splitV (.splitS (.leaf 2 1) (.splitV (.leaf 2 1) (.splitS (.leaf 2 1) (.leaf 2 1))))
(.splitS (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1) (.leaf 2 1))) (.splitV (.splitS (.leaf 2 1) (.leaf 2 1)) (.splitS (.leaf 2 1)
(.leaf 2 1)))))))))))))))))

theorem exteriorTree2_valid :
  checkCertTreeF ⟨1,4⟩ ⟨63,100⟩ exteriorTree2 71 97 100 4 63 200 = true := by
  decide

#print axioms exteriorTree2_valid
end GoldbachLimit
