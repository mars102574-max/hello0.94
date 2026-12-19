import Direct300.Schedule

namespace Direct300.S0244

def slice : Slice := ⟨995106064, 998986052, 2831840224, 2843500489, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 242500 := by decide +kernel

def plan : Schedule 995106064 998986052 2831840224 2843500489 :=
  .leaf slice bounds.1

end Direct300.S0244
