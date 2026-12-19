import Direct300.Schedule

namespace Direct300.S6688

def slice : Slice := ⟨23260616997, 23263937637, 77861907962, 77873551909, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207540 := by decide +kernel

def plan : Schedule 23260616997 23263937637 77861907962 77873551909 :=
  .leaf slice bounds.1

end Direct300.S6688
