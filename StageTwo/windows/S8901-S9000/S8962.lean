import Direct300.Schedule

namespace Direct300.S8962

def slice : Slice := ⟨30761980243, 30765259286, 104340248909, 104351892860, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204941 := by decide +kernel

def plan : Schedule 30761980243 30765259286 104340248909 104351892860 :=
  .leaf slice bounds.1

end Direct300.S8962
