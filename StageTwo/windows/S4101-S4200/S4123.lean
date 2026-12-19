import Direct300.Schedule

namespace Direct300.S4123

def slice : Slice := ⟨14659872311, 14663264321, 47994914848, 48006559859, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212001 := by decide +kernel

def plan : Schedule 14659872311 14663264321 47994914848 48006559859 :=
  .leaf slice bounds.1

end Direct300.S4123
