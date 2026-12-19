import Direct300.Schedule

namespace Direct300.S8949

def slice : Slice := ⟨30719351259, 30722630506, 104188877567, 104200521517, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204953 := by decide +kernel

def plan : Schedule 30719351259 30722630506 104188877567 104200521517 :=
  .leaf slice bounds.1

end Direct300.S8949
