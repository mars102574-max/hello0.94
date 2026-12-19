import Direct300.Schedule

namespace Direct300.S0193

def slice : Slice := ⟨796077675, 800000000, 2237178395, 2248826907, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 245146 := by decide +kernel

def plan : Schedule 796077675 800000000 2237178395 2248826907 :=
  .leaf slice bounds.1

end Direct300.S0193
