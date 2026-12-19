import Direct300.Schedule

namespace Direct300.S7518

def slice : Slice := ⟨26009658935, 26012962825, 87526385968, 87538029916, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206494 := by decide +kernel

def plan : Schedule 26009658935 26012962825 87526385968 87538029916 :=
  .leaf slice bounds.1

end Direct300.S7518
