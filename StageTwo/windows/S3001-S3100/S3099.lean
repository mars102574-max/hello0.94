import Direct300.Schedule

namespace Direct300.S3099

def slice : Slice := ⟨11165378807, 11168814177, 36070425194, 36082070204, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214711 := by decide +kernel

def plan : Schedule 11165378807 11168814177 36070425194 36082070204 :=
  .leaf slice bounds.1

end Direct300.S3099
