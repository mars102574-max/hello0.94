import Direct300.Schedule

namespace Direct300.S0249

def slice : Slice := ⟨1014498064, 1018374099, 2890141554, 2901801820, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 242253 := by decide +kernel

def plan : Schedule 1014498064 1018374099 2890141554 2901801820 :=
  .leaf slice bounds.1

end Direct300.S0249
