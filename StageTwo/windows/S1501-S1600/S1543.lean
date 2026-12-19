import Direct300.Schedule

namespace Direct300.S1543

def slice : Slice := ⟨5744633097, 5748179083, 17950790524, 17962435532, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221625 := by decide +kernel

def plan : Schedule 5744633097 5748179083 17950790524 17962435532 :=
  .leaf slice bounds.1

end Direct300.S1543
