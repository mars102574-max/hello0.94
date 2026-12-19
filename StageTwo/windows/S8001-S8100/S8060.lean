import Direct300.Schedule

namespace Direct300.S8060

def slice : Slice := ⟨27797658972, 27800952973, 93837406546, 93849050493, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205876 := by decide +kernel

def plan : Schedule 27797658972 27800952973 93837406546 93849050493 :=
  .leaf slice bounds.1

end Direct300.S8060
