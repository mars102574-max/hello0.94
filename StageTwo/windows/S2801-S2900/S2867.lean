import Direct300.Schedule

namespace Direct300.S2867

def slice : Slice := ⟨10366993805, 10370441181, 33368783008, 33380428014, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215461 := by decide +kernel

def plan : Schedule 10366993805 10370441181 33368783008 33380428014 :=
  .leaf slice bounds.1

end Direct300.S2867
