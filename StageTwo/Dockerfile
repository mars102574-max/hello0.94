FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git python3 python3-venv zstd unzip make gcc libc6-dev \
 && rm -rf /var/lib/apt/lists/*
ENV PATH="/opt/py/bin:/opt/lean/bin:${PATH}"
RUN python3 -m venv /opt/py && /opt/py/bin/pip install --no-cache-dir --only-binary=:all: python-flint==0.9.0
RUN curl -fL --retry 3 -o /tmp/lean.tar.zst \
    https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-linux.tar.zst \
 && echo "47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4  /tmp/lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean \
 && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
 && rm /tmp/lean.tar.zst \
 && test "$(lean --githash)" = 5045d0056413266e57c625dcd7c365b10e377c52
WORKDIR /job
