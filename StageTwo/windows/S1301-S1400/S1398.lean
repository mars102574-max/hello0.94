import Direct300.Schedule

namespace Direct300.S1398

def slice : Slice := ⟨5229302082, 5232864289, 16262264157, 16273909167, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222638 := by decide +kernel

def plan : Schedule 5229302082 5232864289 16262264157 16273909167 :=
  .leaf slice bounds.1

end Direct300.S1398
