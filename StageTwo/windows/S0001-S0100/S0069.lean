import Direct300.Schedule

namespace Direct300.S0069

def slice : Slice := ⟨299093938, 303163414, 793929425, 805383704, 11454279⟩

theorem bounds : slice.Valid ∧ slice.pages = 254343 := by decide +kernel

def plan : Schedule 299093938 303163414 793929425 805383704 :=
  .leaf slice bounds.1

end Direct300.S0069
