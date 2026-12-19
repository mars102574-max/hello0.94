import Direct300.Schedule

namespace Direct300.S9302

def slice : Slice := ⟨31875964177, 31879238001, 108299191706, 108310835658, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204614 := by decide +kernel

def plan : Schedule 31875964177 31879238001 108299191706 108310835658 :=
  .leaf slice bounds.1

end Direct300.S9302
