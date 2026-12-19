import Direct300.Schedule

namespace Direct300.S6706

def slice : Slice := ⟨23320385240, 23323705494, 78071499050, 78083142998, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207516 := by decide +kernel

def plan : Schedule 23320385240 23323705494 78071499050 78083142998 :=
  .leaf slice bounds.1

end Direct300.S6706
