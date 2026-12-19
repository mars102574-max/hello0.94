import Direct300.Schedule

namespace Direct300.S2379

def slice : Slice := ⟨8677792611, 8681269115, 27686018406, 27697663415, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217282 := by decide +kernel

def plan : Schedule 8677792611 8681269115 27686018406 27697663415 :=
  .leaf slice bounds.1

end Direct300.S2379
