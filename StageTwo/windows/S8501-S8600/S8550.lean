import Direct300.Schedule

namespace Direct300.S8550

def slice : Slice := ⟨29409659143, 29412944806, 99542941753, 99554585703, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205354 := by decide +kernel

def plan : Schedule 29409659143 29412944806 99542941753 99554585703 :=
  .leaf slice bounds.1

end Direct300.S8550
