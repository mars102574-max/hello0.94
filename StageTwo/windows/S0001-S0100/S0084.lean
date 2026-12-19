import Direct300.Schedule

namespace Direct300.S0084

def slice : Slice := ⟨359832077, 363859720, 965743571, 977197848, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 251728 := by decide +kernel

def plan : Schedule 359832077 363859720 965743571 977197848 :=
  .leaf slice bounds.1

end Direct300.S0084
