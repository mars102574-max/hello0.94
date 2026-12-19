import Direct300.Schedule

namespace Direct300.S5722

def slice : Slice := ⟨20042260900, 20045604137, 66613852833, 66625496785, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208953 := by decide +kernel

def plan : Schedule 20042260900 20045604137 66613852833 66625496785 :=
  .leaf slice bounds.1

end Direct300.S5722
