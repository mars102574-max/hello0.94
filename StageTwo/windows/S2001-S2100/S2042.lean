import Direct300.Schedule

namespace Direct300.S2042

def slice : Slice := ⟨7502232639, 7505733351, 23761650226, 23773295237, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218795 := by decide +kernel

def plan : Schedule 7502232639 7505733351 23761650226 23773295237 :=
  .leaf slice bounds.1

end Direct300.S2042
