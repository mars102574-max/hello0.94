import Direct300.Schedule

namespace Direct300.S3939

def slice : Slice := ⟨14035113006, 14038511877, 45852233115, 45863878122, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212430 := by decide +kernel

def plan : Schedule 14035113006 14038511877 45852233115 45863878122 :=
  .leaf slice bounds.1

end Direct300.S3939
