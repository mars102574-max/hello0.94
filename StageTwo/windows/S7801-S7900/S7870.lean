import Direct300.Schedule

namespace Direct300.S7870

def slice : Slice := ⟨27171477046, 27174774430, 91625056157, 91636700107, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206087 := by decide +kernel

def plan : Schedule 27171477046 27174774430 91625056157 91636700107 :=
  .leaf slice bounds.1

end Direct300.S7870
