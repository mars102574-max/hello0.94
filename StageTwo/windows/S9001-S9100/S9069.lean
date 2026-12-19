import Direct300.Schedule

namespace Direct300.S9069

def slice : Slice := ⟨31112749375, 31116026753, 105586151495, 105597795446, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204837 := by decide +kernel

def plan : Schedule 31112749375 31116026753 105586151495 105597795446 :=
  .leaf slice bounds.1

end Direct300.S9069
