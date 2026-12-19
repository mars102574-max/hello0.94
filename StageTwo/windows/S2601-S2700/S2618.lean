import Direct300.Schedule

namespace Direct300.S2618

def slice : Slice := ⟨9506860535, 9510322035, 30469175660, 30480820668, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216344 := by decide +kernel

def plan : Schedule 9506860535 9510322035 30469175660 30480820668 :=
  .leaf slice bounds.1

end Direct300.S2618
