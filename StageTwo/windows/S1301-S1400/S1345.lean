import Direct300.Schedule

namespace Direct300.S1345

def slice : Slice := ⟨5040333724, 5043902323, 15645078657, 15656723666, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223038 := by decide +kernel

def plan : Schedule 5040333724 5043902323 15645078657 15656723666 :=
  .leaf slice bounds.1

end Direct300.S1345
