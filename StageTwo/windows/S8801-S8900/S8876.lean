import Direct300.Schedule

namespace Direct300.S8876

def slice : Slice := ⟨30479923748, 30483204145, 103338869261, 103350513210, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205025 := by decide +kernel

def plan : Schedule 30479923748 30483204145 103338869261 103350513210 :=
  .leaf slice bounds.1

end Direct300.S8876
