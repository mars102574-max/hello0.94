import Direct300.Schedule

namespace Direct300.S8653

def slice : Slice := ⟨29747996197, 29751280173, 100742268541, 100753912491, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205249 := by decide +kernel

def plan : Schedule 29747996197 29751280173 100742268541 100753912491 :=
  .leaf slice bounds.1

end Direct300.S8653
