import Direct300.Schedule

namespace Direct300.S2041

def slice : Slice := ⟨7498731850, 7502232639, 23750005219, 23761650226, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218800 := by decide +kernel

def plan : Schedule 7498731850 7502232639 23750005219 23761650226 :=
  .leaf slice bounds.1

end Direct300.S2041
