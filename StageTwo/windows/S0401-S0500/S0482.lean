import Direct300.Schedule

namespace Direct300.S0482

def slice : Slice := ⟨1900703239, 1904445741, 5604719864, 5616351832, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233907 := by decide +kernel

def plan : Schedule 1900703239 1904445741 5604719864 5616351832 :=
  .leaf slice bounds.1

end Direct300.S0482
