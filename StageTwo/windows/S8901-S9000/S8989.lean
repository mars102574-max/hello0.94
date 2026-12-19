import Direct300.Schedule

namespace Direct300.S8989

def slice : Slice := ⟨30850508908, 30853787529, 104654635543, 104666279493, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204914 := by decide +kernel

def plan : Schedule 30850508908 30853787529 104654635543 104666279493 :=
  .leaf slice bounds.1

end Direct300.S8989
