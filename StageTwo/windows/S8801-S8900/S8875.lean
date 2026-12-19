import Direct300.Schedule

namespace Direct300.S8875

def slice : Slice := ⟨30476643335, 30479923748, 103327225311, 103338869261, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205026 := by decide +kernel

def plan : Schedule 30476643335 30479923748 103327225311 103338869261 :=
  .leaf slice bounds.1

end Direct300.S8875
