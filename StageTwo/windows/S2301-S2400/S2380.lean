import Direct300.Schedule

namespace Direct300.S2380

def slice : Slice := ⟨8681269115, 8684745553, 27697663415, 27709308423, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217278 := by decide +kernel

def plan : Schedule 8681269115 8684745553 27697663415 27709308423 :=
  .leaf slice bounds.1

end Direct300.S2380
