import Direct300.Schedule

namespace Direct300.S8119

def slice : Slice := ⟨27991975074, 27995268043, 94524399558, 94536043508, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205811 := by decide +kernel

def plan : Schedule 27991975074 27995268043 94524399558 94536043508 :=
  .leaf slice bounds.1

end Direct300.S8119
