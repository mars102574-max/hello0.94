import Direct300.Schedule

namespace Direct300.S0449

def slice : Slice := ⟨1776983612, 1780739044, 5220864866, 5232496835, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234715 := by decide +kernel

def plan : Schedule 1776983612 1780739044 5220864866 5232496835 :=
  .leaf slice bounds.1

end Direct300.S0449
