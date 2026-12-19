import Direct300.Schedule

namespace Direct300.S6968

def slice : Slice := ⟨24189568452, 24192883201, 81122213793, 81133857741, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207172 := by decide +kernel

def plan : Schedule 24189568452 24192883201 81122213793 81133857741 :=
  .leaf slice bounds.1

end Direct300.S6968
