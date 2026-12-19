import Direct300.Schedule

namespace Direct300.S0434

def slice : Slice := ⟨1720602620, 1724364277, 5046385321, 5058017291, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235104 := by decide +kernel

def plan : Schedule 1720602620 1724364277 5046385321 5058017291 :=
  .leaf slice bounds.1

end Direct300.S0434
