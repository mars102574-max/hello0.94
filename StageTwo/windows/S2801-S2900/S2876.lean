import Direct300.Schedule

namespace Direct300.S2876

def slice : Slice := ⟨10398018254, 10401465145, 33473588093, 33485233100, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215431 := by decide +kernel

def plan : Schedule 10398018254 10401465145 33473588093 33485233100 :=
  .leaf slice bounds.1

end Direct300.S2876
