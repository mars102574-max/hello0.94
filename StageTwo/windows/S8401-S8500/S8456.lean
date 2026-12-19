import Direct300.Schedule

namespace Direct300.S8456

def slice : Slice := ⟨29100732936, 29104020158, 98448410508, 98460054459, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205452 := by decide +kernel

def plan : Schedule 29100732936 29104020158 98448410508 98460054459 :=
  .leaf slice bounds.1

end Direct300.S8456
