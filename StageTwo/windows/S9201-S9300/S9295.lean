import Direct300.Schedule

namespace Direct300.S9295

def slice : Slice := ⟨31853046991, 31856320920, 108217684061, 108229328011, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204621 := by decide +kernel

def plan : Schedule 31853046991 31856320920 108217684061 108229328011 :=
  .leaf slice bounds.1

end Direct300.S9295
