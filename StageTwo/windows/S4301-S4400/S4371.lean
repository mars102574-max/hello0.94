import Direct300.Schedule

namespace Direct300.S4371

def slice : Slice := ⟨15500000000, 15503382963, 50882877185, 50894521136, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211436 := by decide +kernel

def plan : Schedule 15500000000 15503382963 50882877185 50894521136 :=
  .leaf slice bounds.1

end Direct300.S4371
