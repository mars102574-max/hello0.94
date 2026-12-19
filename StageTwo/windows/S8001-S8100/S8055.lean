import Direct300.Schedule

namespace Direct300.S8055

def slice : Slice := ⟨27781188700, 27784482790, 93779186798, 93790830749, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205881 := by decide +kernel

def plan : Schedule 27781188700 27784482790 93779186798 93790830749 :=
  .leaf slice bounds.1

end Direct300.S8055
