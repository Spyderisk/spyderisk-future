#!/bin/sh
# Run each rule on the office model, and print the dataset it leaves.
# Needs the Fuseki that system_modeler/tools/fuseki/setup_fuseki.sh installs.
cd "$(dirname "$0")"
jar=$(echo ../../system_modeler/tools/fuseki/apache-jena-fuseki-*/fuseki-server.jar)

echo "== Rule 1"
java -cp "$jar" arq.update --data=properties.trig --update=load.ru --update=rule1.ru --dump

echo "== Rule 2"
java -cp "$jar" arq.update --data=properties.trig --update=load.ru --update=rule2.ru --dump
