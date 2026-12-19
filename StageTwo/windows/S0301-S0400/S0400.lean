import Direct300.Schedule

namespace Direct300.S0400

def slice : Slice := ⟨1592428717, 1596214590, 4650841764, 4662502027, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 236618 := by decide +kernel

def plan : Schedule 1592428717 1596214590 4650841764 4662502027 :=
  .leaf slice bounds.1

end Direct300.S0400
