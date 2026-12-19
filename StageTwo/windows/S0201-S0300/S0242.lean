import Direct300.Schedule

namespace Direct300.S0242

def slice : Slice := ⟨987343678, 991225273, 2808519689, 2820179955, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242600 := by decide +kernel

def plan : Schedule 987343678 991225273 2808519689 2820179955 :=
  .leaf slice bounds.1

end Direct300.S0242
