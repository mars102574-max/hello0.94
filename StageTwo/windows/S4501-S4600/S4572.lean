import Direct300.Schedule

namespace Direct300.S4572

def slice : Slice := ⟨16179300444, 16182676711, 53223311017, 53234954966, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211017 := by decide +kernel

def plan : Schedule 16179300444 16182676711 53223311017 53234954966 :=
  .leaf slice bounds.1

end Direct300.S4572
