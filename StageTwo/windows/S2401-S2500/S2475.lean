import Direct300.Schedule

namespace Direct300.S2475

def slice : Slice := ⟨9011239646, 9014709935, 28803939311, 28815584320, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216894 := by decide +kernel

def plan : Schedule 9011239646 9014709935 28803939311 28815584320 :=
  .leaf slice bounds.1

end Direct300.S2475
