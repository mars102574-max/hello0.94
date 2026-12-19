import Direct300.Schedule

namespace Direct300.S6936

def slice : Slice := ⟨24083485584, 24086800994, 80749607413, 80761251363, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207214 := by decide +kernel

def plan : Schedule 24083485584 24086800994 80749607413 80761251363 :=
  .leaf slice bounds.1

end Direct300.S6936
