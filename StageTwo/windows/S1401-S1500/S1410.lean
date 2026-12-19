import Direct300.Schedule

namespace Direct300.S1410

def slice : Slice := ⟨5272040792, 5275601588, 16402004271, 16413649279, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222550 := by decide +kernel

def plan : Schedule 5272040792 5275601588 16402004271 16413649279 :=
  .leaf slice bounds.1

end Direct300.S1410
