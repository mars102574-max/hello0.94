import Direct300.Schedule

namespace Direct300.S3387

def slice : Slice := ⟨12152780513, 12156202271, 39424187910, 39435832919, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213860 := by decide +kernel

def plan : Schedule 12152780513 12156202271 39424187910 39435832919 :=
  .leaf slice bounds.1

end Direct300.S3387
