import Direct300.Schedule

namespace Direct300.S2476

def slice : Slice := ⟨9014709935, 9018180160, 28815584320, 28827229330, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216890 := by decide +kernel

def plan : Schedule 9014709935 9018180160 28815584320 28827229330 :=
  .leaf slice bounds.1

end Direct300.S2476
