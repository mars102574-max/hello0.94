import Direct300.Schedule

namespace Direct300.S7851

def slice : Slice := ⟨27108823322, 27112121049, 91403821117, 91415465067, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206108 := by decide +kernel

def plan : Schedule 27108823322 27112121049 91403821117 91415465067 :=
  .leaf slice bounds.1

end Direct300.S7851
