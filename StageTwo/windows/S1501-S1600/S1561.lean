import Direct300.Schedule

namespace Direct300.S1561

def slice : Slice := ⟨5808444692, 5811988782, 18160400692, 18172045703, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221506 := by decide +kernel

def plan : Schedule 5808444692 5811988782 18160400692 18172045703 :=
  .leaf slice bounds.1

end Direct300.S1561
